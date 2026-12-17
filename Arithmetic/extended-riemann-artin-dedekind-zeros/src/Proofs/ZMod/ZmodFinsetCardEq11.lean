module

public import Proofs.Measure.MeasureZmodExp8

@[expose] public section

noncomputable section

namespace aux_sym_10207.aux_sym_5838.ZmodFinsetNs7

open aux_sym_10207.aux_sym_5838

theorem aux_eq_lem_1754 (L M a : ℕ) (ha : 0 < a) :
    (L + M) / a = L / a + M / a + (L % a + M % a) / a := by
  have h1 := Nat.div_add_mod L a
  have h2 := Nat.div_add_mod M a
  have h3 := Nat.div_add_mod (L % a + M % a) a
  have h : L + M = a * (L / a + M / a + (L % a + M % a) / a) + (L % a + M % a) % a := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), add_zero]

theorem aux_eq_lem_8371 (L M a : ℕ) : (L + M) % a + a * ((L % a + M % a) / a) = L % a + M % a := by
  rw [Nat.add_mod]
  exact Nat.mod_add_div _ _

theorem aux_eq_lem_7165 {a x y r s : ℕ} (ha : 0 < a) (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have h1 : (a * x + r) / a = x := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (a * y + s) / a = y := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, add_zero]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem aux_eq_lem_9657 {σ : Type} {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (X : Box Q) (D : Box q) (α : σ)
    (h : (X α).val + (D α).val < Q α) : (zmodDef_292 X D α).val = (X α).val + (D α).val := by
  have hD : (D α).val < Q α := by omega
  simp only [zmodDef_292]
  rw [ZMod.val_add_of_lt (by rwa [ZMod.val_natCast_of_lt hD]), ZMod.val_natCast_of_lt hD]

variable {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : aux_sym_6449 Pl h_step_43816 σ)

theorem aux_sym_8636 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.aux_sym_4055 a q (e.up π) = a * q (e.up π) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [aux_sym_6449.aux_sym_4055, h] <;> rfl

theorem aux_sym_1770 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.aux_sym_4055 a q (e.lo π) = q (e.lo π) / a := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [aux_sym_6449.aux_sym_4055, h] <;> rfl

theorem aux_eq_lem_7825 (a : ℕ) (q : σ → ℕ) (i : h_step_43816) : e.aux_sym_4055 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp only [aux_sym_6449.aux_sym_4055, Equiv.symm_apply_apply]

variable {q : σ → ℕ}

theorem aux_eq_lem_1656 (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.auxDef_11200 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [aux_sym_6449.ex, h] <;> rfl

theorem aux_lem_1198 (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.auxDef_2378 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [aux_sym_6449.ex, h] <;> rfl

theorem zmod_eq_lem_189 (a : ℕ) (w : ℤ) (X' : Box (e.aux_sym_4055 a q)) (i : h_step_43816) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp only [aux_sym_6449.ex, Equiv.symm_apply_apply]

theorem aux_lt_lem_692 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (X : Box (e.aux_sym_4055 a q)) (π : Pl) :
    e.auxDef_2378 a X π < q (e.lo π) := by
  have ha0 : 0 < a := ha.1
  have hx : (X (e.lo π)).val < q (e.lo π) / a := (ZMod.val_lt _).trans_eq (aux_sym_1770 e a q π)
  have aux_sym_2075 : a * (q (e.lo π) / a) = q (e.lo π) := Nat.mul_div_cancel' (ha.2 π)
  have hr := Nat.mod_lt (X (e.up π)).val ha0
  have hm : a * ((X (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a hx
  rw [Nat.mul_add, aux_sym_2075] at hm
  unfold aux_sym_6449.auxDef_2378
  omega

theorem aux_eq_lem_374 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a Q α)] (X' : Box (e.aux_sym_4055 a Q))
    (D : Box (e.aux_sym_4055 a q)) (π : Pl) (aux_sym_10764 : (X' (e.up π)).val + (D (e.up π)).val < e.aux_sym_4055 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.aux_sym_4055 a Q (e.lo π)) :
    ((e.auxDef_2378 a (zmodDef_292 X' D) π : ℕ) : ℤ) = e.auxDef_2378 a X' π +
      ((e.auxDef_2378 a D π : ℤ) - a * ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)) := by
  have hm := congrArg (Nat.cast : ℕ → ℤ) (aux_eq_lem_8371 (X' (e.up π)).val (D (e.up π)).val a)
  push_cast at hm
  simp only [aux_sym_6449.auxDef_2378, aux_eq_lem_9657 X' D _ aux_sym_10764, aux_eq_lem_9657 X' D _ hlo]
  push_cast
  linear_combination hm

variable [∀ α, NeZero (q α)]

theorem aux_injective_lem_206 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) (w : ℤ) :
    Function.Injective (e.ex (q := q) a w) := by
  have ha0 : 0 < a := ha.1
  intro X Y hXY
  funext α
  obtain ⟨s, rfl⟩ := Equiv.surjective e α
  apply ZMod.val_injective
  rcases s with ⟨π, i⟩ | j
  · have hlo := congrFun hXY (e.lo π)
    have aux_sym_10764 := congrFun hXY (e.up π)
    rw [aux_lem_1198, aux_lem_1198] at hlo
    rw [aux_eq_lem_1656, aux_eq_lem_1656] at aux_sym_10764
    have aux_sym_8976 : e.auxDef_2378 a X π = e.auxDef_2378 a Y π := by
      have h := congrArg ZMod.val hlo
      rwa [ZMod.val_natCast_of_lt (aux_lt_lem_692 e ha X π), ZMod.val_natCast_of_lt (aux_lt_lem_692 e ha Y π)] at h
    have h_step_7295 : a * (X (e.lo π)).val + (X (e.up π)).val % a =
        a * (Y (e.lo π)).val + (Y (e.up π)).val % a := aux_sym_8976
    obtain ⟨hxy, aux_sym_3024⟩ := aux_eq_lem_7165 ha0 (Nat.mod_lt _ ha0) (Nat.mod_lt _ ha0) h_step_7295
    have e1 : (((X (e.up π)).val / a : ℕ) : ℤ) =
        e.auxDef_11200 a w X π + (X (e.lo π)).val + w * (e.auxDef_2378 a X π : ℤ) := by
      unfold aux_sym_6449.auxDef_11200; ring
    have e2 : (((Y (e.up π)).val / a : ℕ) : ℤ) =
        e.auxDef_11200 a w Y π + (Y (e.lo π)).val + w * (e.auxDef_2378 a Y π : ℤ) := by
      unfold aux_sym_6449.auxDef_11200; ring
    have key : ((((X (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) =
        ((((Y (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) := by
      rw [e1, e2, hxy, aux_sym_8976]
      push_cast
      rw [aux_sym_10764]
    rw [Int.cast_natCast, Int.cast_natCast] at key
    have h_step_45997 : (X (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (aux_sym_8636 e a q π)
    have h_step_21911 : (Y (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (aux_sym_8636 e a q π)
    have aux_sym_2075 := congrArg ZMod.val key
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_step_45997),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul h_step_21911)] at aux_sym_2075
    have hL : (X (e.up π)).val = (Y (e.up π)).val := by
      calc (X (e.up π)).val = a * ((X (e.up π)).val / a) + (X (e.up π)).val % a :=
            (Nat.div_add_mod _ a).symm
        _ = a * ((Y (e.up π)).val / a) + (Y (e.up π)).val % a := by rw [aux_sym_2075, aux_sym_3024]
        _ = (Y (e.up π)).val := Nat.div_add_mod _ a
    fin_cases i
    · exact hL
    · exact hxy
  · have aux_sym_8526 := congrFun hXY (e (Sum.inr j))
    rw [zmod_eq_lem_189, zmod_eq_lem_189] at aux_sym_8526
    have hX : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (aux_eq_lem_7825 e a q j)
    have hY : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (aux_eq_lem_7825 e a q j)
    have h := congrArg ZMod.val aux_sym_8526
    rwa [ZMod.val_natCast_of_lt hX, ZMod.val_natCast_of_lt hY] at h

theorem card_eq_lem_131 {a : ℕ} [∀ α, NeZero (e.aux_sym_4055 a q α)] (ha : e.AuxNs1035 a q) :
    Fintype.card (Box (e.aux_sym_4055 a q)) = Fintype.card (Box q) := by
  letI : Fintype h_step_43816 :=
    Fintype.ofInjective (fun j => e (Sum.inr j)) fun j k h => Sum.inr_injective (Equiv.injective e h)
  simp only [Fintype.card_pi, ZMod.card]
  rw [← Equiv.prod_comp e (e.aux_sym_4055 a q), ← Equiv.prod_comp e q, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    change e.aux_sym_4055 a q (e.up π) * e.aux_sym_4055 a q (e.lo π) = q (e.up π) * q (e.lo π)
    rw [aux_sym_8636, aux_sym_1770, mul_comm a, mul_assoc, Nat.mul_div_cancel' (ha.2 π)]
  · exact Finset.prod_congr rfl fun j _ => aux_eq_lem_7825 e a q j

end aux_sym_10207.aux_sym_5838.ZmodFinsetNs7

module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasureZmodFinsetLe5
public import Proofs.Measure.MeasureZmodFinset8

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem zmod_le_lem_12 {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → ZMod q₁} {Y : aux_sym_1797 → ZMod aux_sym_1177}
    (hXY : AuxNs2909 (aux_sym_352 X Y)) (m : ℕ) [NeZero m] (hm₁ : m ≤ q₁) (h_step_50965 : m ≤ aux_sym_1177) :
    ∃ E₆ E' : aux_sym_1797 → ZMod m, AuxNs2909 (aux_sym_352 E₆ E') ∧
      Indep E' (aux_sym_352 (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) E₆) ∧
      aux_sym_297 (fun ω => E₆ ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) ω) ≤ (m : ℝ) / q₁ ∧
      aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) ≤ (m : ℝ) / aux_sym_1177 := by
  classical
  obtain ⟨hX, hY, h_step_8798⟩ := aux_sym_3104.1 hXY
  set Z : aux_sym_1797 → ZMod q₁ := aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω with h_step_28647
  have aux_sym_5944 : AuxNs2909 Z ∧ Indep Z Y := by
    exact Indep.aux_sym_4519 hX h_step_8798 fun y : ZMod aux_sym_1177 => Equiv.addRight (((6 : ℤ) * ((y.val : ℕ) : ℤ) : ℤ) : ZMod q₁)
  obtain ⟨h_step_9000, h_step_43554, h_step_28857⟩ := aux_lem_9289 (ZMod m) hXY.1
  obtain ⟨F', hF', h_step_54223⟩ := aux_lem_9289 (ZMod m) (hXY.1.aux_sym_352 h_step_43554.1)
  have hA : AuxNs2909 (aux_sym_352 (aux_sym_352 Z Y) h_step_9000) := by
    refine aux_sym_3104.2 ⟨aux_sym_3104.2 ⟨aux_sym_5944.1, hY, aux_sym_5944.2⟩, h_step_43554, ?_⟩
    refine (h_step_28857.symm).mono ?_ (aux_sym_1069.aux_lem_22342 _)
    intro ω ω' e
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    simp [h_step_28647, aux_sym_76, aux_sym_1850, e.1, e.2]
  have hB : AuxNs2909 (aux_sym_352 (aux_sym_352 (aux_sym_352 Z Y) h_step_9000) F') := by
    refine aux_sym_3104.2 ⟨hA, hF', ?_⟩
    refine (h_step_54223.symm).mono ?_ (aux_sym_1069.aux_lem_22342 _)
    intro ω ω' e
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    simp [h_step_28647, aux_sym_76, aux_sym_1850, e.1.1, e.1.2, e.2]
  let eqv : ((ZMod q₁ × ZMod aux_sym_1177) × ZMod m) × ZMod m ≃ (ZMod aux_sym_1177 × ZMod m) × (ZMod q₁ × ZMod m) :=
    { toFun := fun x => ((x.1.1.2, x.2), (x.1.1.1, x.1.2))
      invFun := fun y => (((y.2.1, y.1.1), y.2.2), y.1.2)
      left_inv := fun x => rfl
      right_inv := fun y => rfl }
  have hC : AuxNs2909 (aux_sym_352 (aux_sym_352 Y F') (aux_sym_352 Z h_step_9000)) := by
    have := aux_sym_1069.aux_lem_17925 hB eqv
    exact this
  obtain ⟨h_step_52333, h_step_27221, hind⟩ := aux_sym_3104.1 hC
  obtain ⟨-, -, h_step_45534⟩ := aux_sym_3104.1 h_step_27221
  obtain ⟨-, -, h_step_30456⟩ := aux_sym_3104.1 h_step_52333
  have hψ : ∀ c : ZMod m, ∃ v, v < m ∧ ((v : ℕ) : ZMod m) = c ∧ ∀ v', v' < m → ((v' : ℕ) : ZMod m) = c → v' = v := by
    intro c
    refine ⟨c.val, ZMod.val_lt c, ZMod.natCast_zmod_val c, fun v' hv' e => ?_⟩
    rw [← e, ZMod.val_natCast_of_lt hv']
  have hm0 : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  set E₆ := AuxNs5438.zmodDef_302 m (q₁ / m) (fun v : ℕ => (v : ZMod m)) Z h_step_9000 with h_step_29882
  set E' := AuxNs5438.zmodDef_302 m (aux_sym_1177 / m) (fun v : ℕ => (v : ZMod m)) Y F' with h_step_42058
  have u₆ : AuxNs2909 E₆ := AuxNs5438.of_zmod_card_lem_3 (ZMod.card m) (Nat.mul_div_le q₁ m) hψ aux_sym_5944.1 h_step_43554 h_step_45534
  have u' : AuxNs2909 E' := AuxNs5438.of_zmod_card_lem_3 (ZMod.card m) (Nat.mul_div_le aux_sym_1177 m) hψ hY hF' h_step_30456
  have f₆ : auxDef_10189 (aux_sym_352 (aux_sym_1850 Z) E₆) (aux_sym_352 Z h_step_9000) := by
    intro ω ω' e
    simp only [aux_sym_352, Prod.mk.injEq] at e ⊢
    simp [h_step_29882, AuxNs5438.zmodDef_302, aux_sym_1850, e.1, e.2]
  have f' : auxDef_10189 E' (aux_sym_352 Y F') := by
    intro ω ω' e
    simp only [aux_sym_352, Prod.mk.injEq] at e
    simp [h_step_42058, AuxNs5438.zmodDef_302, e.1, e.2]
  have h_step_5858 : Indep E' (aux_sym_352 (aux_sym_1850 Z) E₆) := hind.mono f' f₆
  have h_step_50347 : Indep E₆ E' := (h_step_5858.mono (aux_sym_1069.aux_lem_22342 _) (aux_sym_1069.aux_sym_2975 (aux_sym_1850 Z) E₆)).symm
  refine ⟨E₆, E', aux_sym_3104.2 ⟨u₆, u', h_step_50347⟩, h_step_5858, ?_, ?_⟩
  · refine (AuxNs5438.aux_le_lem_3836 (B := fun ω => m * (q₁ / m) ≤ (Z ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [h_step_29882, AuxNs5438.eq_of_zmod_lem_293 hlt]
      simp [aux_sym_4713, aux_sym_1850, ZMod.natCast_mod]
    · rw [AuxNs5438.le_of_zmod_lem_48 aux_sym_5944.1 (Nat.mul_div_le q₁ m)]
      have h1 : q₁ - m * (q₁ / m) < m := by
        have := Nat.mod_lt q₁ hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le
  · refine (AuxNs5438.aux_le_lem_3836 (B := fun ω => m * (aux_sym_1177 / m) ≤ (Y ω).val) fun ω h => ?_).trans ?_
    · by_contra hlt
      push_neg at hlt
      apply h
      rw [h_step_42058, AuxNs5438.eq_of_zmod_lem_293 hlt]
      simp [aux_sym_4713, aux_sym_1850, ZMod.natCast_mod]
    · rw [AuxNs5438.le_of_zmod_lem_48 hY (Nat.mul_div_le aux_sym_1177 m)]
      have h1 : aux_sym_1177 - m * (aux_sym_1177 / m) < m := by
        have := Nat.mod_lt aux_sym_1177 hm0
        rw [← Nat.mod_eq_sub_mul_div] at *
        omega
      have hq : (0 : ℝ) < aux_sym_1177 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne aux_sym_1177)
      rw [div_le_div_iff_of_pos_right hq]
      exact_mod_cast h1.le

theorem zmod_le_lem_43 {q₁ aux_sym_1177 : ℕ} [NeZero q₁] [NeZero aux_sym_1177] {X : aux_sym_1797 → ZMod q₁} {Y : aux_sym_1797 → ZMod aux_sym_1177}
    (hXY : AuxNs2909 (aux_sym_352 X Y)) {m : ℕ} [NeZero m] {E₆ E' : aux_sym_1797 → ZMod m} (v : ℕ) (aux_sym_6589 : v ≤ 6) :
    aux_sym_297 (fun ω => E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω => (v : ℤ) * aux_sym_1850 Y ω)) ω) ≤
      aux_sym_297 (fun ω => E₆ ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) ω) +
        aux_sym_297 (fun ω => E' ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) + 12 * (aux_sym_1177 : ℝ) / q₁ := by
  classical
  obtain ⟨hX, -, -⟩ := aux_sym_3104.1 hXY
  have hcast : ∀ (a : ZMod q₁) (y c : ℕ), a.val + c * y < q₁ →
      (a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁)).val = a.val + c * y := by
    intro a y c h
    have e : a + (((c : ℤ) * (y : ℤ) : ℤ) : ZMod q₁) = ((a.val + c * y : ℕ) : ZMod q₁) := by
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      push_cast
      ring
    rw [e, ZMod.val_natCast_of_lt h]
  have key : ∀ ω, E₆ ω - ((6 - v : ℕ) : ZMod m) * E' ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω => (v : ℤ) * aux_sym_1850 Y ω)) ω →
      (E₆ ω ≠ aux_sym_4713 m (aux_sym_1850 (aux_sym_76 X fun ω => 6 * aux_sym_1850 Y ω)) ω ∨ E' ω ≠ aux_sym_4713 m (aux_sym_1850 Y) ω) ∨
        q₁ - 6 * aux_sym_1177 ≤ (X ω).val := by
    intro ω h
    by_contra hc
    simp only [not_or, ne_eq, not_not, not_le] at hc
    obtain ⟨⟨h₆, h'⟩, hlt⟩ := hc
    apply h
    have hy : (Y ω).val < aux_sym_1177 := ZMod.val_lt _
    have hvy : v * (Y ω).val ≤ 6 * (Y ω).val := Nat.mul_le_mul_right _ aux_sym_6589
    have hw : (X ω).val + 6 * (Y ω).val < q₁ := by omega
    have hwv : (X ω).val + v * (Y ω).val < q₁ := by omega
    have v6 : (aux_sym_76 X (fun ω => 6 * aux_sym_1850 Y ω) ω).val = (X ω).val + 6 * (Y ω).val := by
      show (X ω + ((6 * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      simpa only [Nat.cast_ofNat] using hcast (X ω) (Y ω).val 6 hw
    have aux_sym_4028 : (aux_sym_76 X (fun ω => (v : ℤ) * aux_sym_1850 Y ω) ω).val = (X ω).val + v * (Y ω).val := by
      show (X ω + (((v : ℤ) * ((Y ω).val : ℤ) : ℤ) : ZMod q₁)).val = _
      exact hcast (X ω) (Y ω).val v hwv
    rw [h₆, h']
    show (((aux_sym_76 X (fun ω => 6 * aux_sym_1850 Y ω) ω).val : ℤ) : ZMod m) -
        ((6 - v : ℕ) : ZMod m) * (((Y ω).val : ℤ) : ZMod m) =
      (((aux_sym_76 X (fun ω => (v : ℤ) * aux_sym_1850 Y ω) ω).val : ℤ) : ZMod m)
    rw [v6, aux_sym_4028]
    push_cast [Nat.cast_sub aux_sym_6589]
    ring
  have hW : aux_sym_297 (fun ω => q₁ - 6 * aux_sym_1177 ≤ (X ω).val) ≤ 12 * (aux_sym_1177 : ℝ) / q₁ := by
    rw [AuxNs5438.le_of_zmod_lem_48 hX (Nat.sub_le q₁ (6 * aux_sym_1177))]
    have hq : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
    rw [div_le_div_iff_of_pos_right hq]
    have h12 : q₁ - (q₁ - 6 * aux_sym_1177) ≤ 12 * aux_sym_1177 := by omega
    exact_mod_cast h12
  exact (AuxNs5438.aux_le_lem_3836 key).trans ((AuxNs5438.aux_le_lem_7950 _ _).trans
    (add_le_add (AuxNs5438.aux_le_lem_7950 _ _) hW))

end aux_sym_9833

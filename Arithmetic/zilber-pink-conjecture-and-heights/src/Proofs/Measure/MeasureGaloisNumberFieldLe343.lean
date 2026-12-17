module
public import Proofs.Measure.MeasureGaloisNumberField317
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureZmodNnrealLe14
public import Proofs.Measure.MeasureZmodFinsetLe5

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.MeasureGaloisNs224
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833.Field

theorem le_of_zmod_lem_60 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {s : aux_sym_1797 → ℤ} {a : ℝ} (ha : 0 ≤ a)
    {Q : ℕ} (hQ : 0 < Q) (hs : ∀ o, (|s o| : ℝ) ≤ a) :
    aux_sym_297 (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((q / Q * Q : ℕ) : ℤ))) ≤
      (2 * a + Q) / q := by
  classical
  set M := q / Q * Q
  set c := ⌈a⌉₊
  set f := ⌊a⌋₊
  have hfl : ((f : ℕ) : ℤ) = ⌊a⌋ := Int.natCast_floor_eq_floor ha
  have hsub : ∀ o, ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < (M : ℤ)) →
      (X o).val < c ∨ M ≤ (X o).val + f := by
    intro o h
    have hso := hs o
    have h1 : (s o : ℝ) ≤ a := le_trans (le_abs_self _) hso
    have h2 : -(s o : ℝ) ≤ a := le_trans (neg_le_abs _) hso
    by_cases h0 : 0 ≤ ((X o).val : ℤ) + s o
    · right
      have hlt : ¬ (((X o).val : ℤ) + s o < (M : ℤ)) := fun hh => h ⟨h0, hh⟩
      have aux_sym_9274 : s o ≤ ⌊a⌋ := Int.le_floor.mpr (by exact_mod_cast h1)
      rw [← hfl] at aux_sym_9274
      omega
    · left
      have hneg : (((X o).val : ℤ) : ℝ) + (s o : ℝ) < 0 := by exact_mod_cast (lt_of_not_ge h0)
      have hx : ((X o).val : ℝ) < a := by push_cast at hneg; linarith
      exact Nat.lt_ceil.mpr hx
  have hA : aux_sym_297 (fun o => (X o).val < c) ≤ (c : ℝ) / q := by
    rw [aux_sym_9833.AuxNs5438.finset_of_zmod_lem_9 hX (· < c)]
    gcongr
    calc ((Finset.range q).filter (· < c)).card ≤ (Finset.range c).card :=
          Finset.card_le_card (fun v aux_sym_6589 => by simp only [Finset.mem_filter] at aux_sym_6589; simpa using aux_sym_6589.2)
      _ = c := by simp
  have hB : aux_sym_297 (fun o => M ≤ (X o).val + f) ≤ ((q - (M - f) : ℕ) : ℝ) / q := by
    rw [aux_sym_9833.AuxNs5438.finset_of_zmod_lem_9 hX (fun v => M ≤ v + f)]
    gcongr
    calc ((Finset.range q).filter (fun v => M ≤ v + f)).card ≤ (Finset.Ico (M - f) q).card :=
          Finset.card_le_card (fun v aux_sym_6589 => by
            simp only [Finset.mem_filter, Finset.mem_range] at aux_sym_6589
            simp only [Finset.mem_Ico]
            omega)
      _ = q - (M - f) := by simp
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have aux_sym_3024 : q % Q + M = q := Nat.mod_add_div' q Q
  have hmodlt : q % Q < Q := Nat.mod_lt q hQ
  have h_step_40890 : ((q - (M - f) : ℕ) : ℝ) ≤ (Q : ℝ) - 1 + f := by
    have : q - (M - f) ≤ Q - 1 + f := by omega
    calc ((q - (M - f) : ℕ) : ℝ) ≤ ((Q - 1 + f : ℕ) : ℝ) := by exact_mod_cast this
      _ = (Q : ℝ) - 1 + f := by
          rw [Nat.cast_add, Nat.cast_sub (by omega)]
          simp
  have aux_sym_446 : (c : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have aux_sym_8343 : (f : ℝ) ≤ a := Nat.floor_le ha
  calc aux_sym_297 (fun o => ¬ (0 ≤ ((X o).val : ℤ) + s o ∧ ((X o).val : ℤ) + s o < ((M : ℕ) : ℤ)))
      ≤ aux_sym_297 (fun o => (X o).val < c ∨ M ≤ (X o).val + f) := by
        unfold aux_sym_297
        exact measureReal_mono (fun o ho => hsub o ho)
    _ ≤ aux_sym_297 (fun o => (X o).val < c) + aux_sym_297 (fun o => M ≤ (X o).val + f) := by
        unfold aux_sym_297
        rw [Set.setOf_or]
        exact measureReal_union_le _ _
    _ ≤ (c : ℝ) / q + ((q - (M - f) : ℕ) : ℝ) / q := add_le_add hA hB
    _ ≤ (2 * a + Q) / q := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) hq.le

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {ω : AuxNs26} {Y : ℕ} {ζ : ℝ}

theorem card_le_of_alg_hom_lem (T : w.AuxNs6106 ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (hY : 2 ≤ Y)
    (hN : 2 ≤ N') {Q : ℕ} (hQ : 0 < Q) (hQq : Q ≤ Y * N') {t : ℝ} {u u' : 𝓞 L}
    (hb : ∀ o j, (|(w.aux_decl_33 β).repr (u * T.aux_sym_3093 β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N') ∧
      (|(w.aux_decl_33 β).repr (u' * T.aux_sym_3093 β N' o) j| : ℝ) ≤ t * ((Y : ℝ) * N')) :
    aux_sym_297 (fun o => ¬ ∀ j, (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j ∧
             (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
      (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j ∧
        (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
      2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
  classical
  have h_step_48149 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have h_step_7190 : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hq : (0 : ℝ) < (Y : ℝ) * N' := mul_pos h_step_48149 h_step_7190
  rcases lt_or_ge t 0 with ht | ht
  · by_cases hD : IsEmpty w.D
    · have h0 : aux_sym_297 (fun o => ¬ ∀ j, (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j ∧
          (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ)) ∧
          (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j ∧
          (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) = 0 := by
        unfold aux_sym_297
        simp [IsEmpty.forall_iff]
      rw [h0, Fintype.card_eq_zero]
      simp
    · exfalso
      obtain ⟨j⟩ := not_isEmpty_iff.mp hD
      obtain ⟨o⟩ := nonempty_of_isProbabilityMeasure (aux_sym_7730)
      have h1 := (hb o j).1
      have h2 : t * ((Y : ℝ) * N') < 0 := mul_neg_of_neg_of_pos ht hq
      linarith [abs_nonneg ((((w.aux_decl_33 β).repr (u * T.aux_sym_3093 β N' o) j : ℤ)) : ℝ)]
  · set a := t * ((Y : ℝ) * N') with h_step_6211
    have ha : 0 ≤ a := mul_nonneg ht hq.le
    have h_step_50148 : ∀ o j, (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j =
        ((T.algHomDef_98 β N' o j).val : ℤ) + (w.aux_decl_33 β).repr (u * T.aux_sym_3093 β N' o) j := by
      intro o j
      change (w.aux_decl_33 β).repr (aux_sym_1850 (w.aux_decl_33 β) (T.algHomDef_98 β N' o) + u * T.aux_sym_3093 β N' o) j = _
      rw [map_add, Finsupp.add_apply, aux_eq_lem_9834]
    have h_step_22087 : ∀ o j, (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j =
        ((T.algHomDef_73 β N' o j).val : ℤ) + (w.aux_decl_33 β).repr (u' * T.aux_sym_3093 β N' o) j := by
      intro o j
      change (w.aux_decl_33 β).repr (aux_sym_1850 (w.aux_decl_33 β) (T.algHomDef_73 β N' o) + u' * T.aux_sym_3093 β N' o) j = _
      rw [map_add, Finsupp.add_apply, aux_eq_lem_9834]
    have hcast : (((Y * N' : ℕ) : ℝ)) = (Y : ℝ) * N' := by push_cast; ring
    have h_step_1173 : ∀ j, aux_sym_297 (fun o => ¬ (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j ∧
        (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_step_50148]
      have hX : AuxNs2909 (fun o => T.algHomDef_98 β N' o j) :=
        aux_sym_9833.aux_lem_23252 (E := fun j o => T.algHomDef_98 β N' o j) (T.of_alg_hom_lem_130 β hY hN) j
      have := le_of_zmod_lem_60 (q := Y * N') hX (s := fun o => (w.aux_decl_33 β).repr (u * T.aux_sym_3093 β N' o) j) ha hQ
        (fun o => (hb o j).1)
      rwa [hcast] at this
    have h_step_34738 : ∀ j, aux_sym_297 (fun o => ¬ (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j ∧
        (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ≤
        (2 * a + Q) / ((Y : ℝ) * N') := by
      intro j
      simp only [h_step_22087]
      have hX : AuxNs2909 (fun o => T.algHomDef_73 β N' o j) :=
        aux_sym_9833.aux_lem_23252 (E := fun j o => T.algHomDef_73 β N' o j) (T.of_alg_hom_lem_217 β hY hN) j
      have := le_of_zmod_lem_60 (q := Y * N') hX (s := fun o => (w.aux_decl_33 β).repr (u' * T.aux_sym_3093 β N' o) j) ha hQ
        (fun o => (hb o j).2)
      rwa [hcast] at this
    calc _ ≤ aux_sym_297 (fun o => ∃ j ∈ (Finset.univ : Finset w.D),
          (¬ (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j ∧
            (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j ∧
            (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold aux_sym_297
          refine measureReal_mono (fun o ho => ?_)
          obtain ⟨j, hj⟩ := not_forall.mp ho
          exact ⟨j, Finset.mem_univ _, not_and_or.mp hj⟩
      _ ≤ ∑ j ∈ (Finset.univ : Finset w.D), aux_sym_297 (fun o =>
          (¬ (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j ∧
            (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (false, u) o) j < ((Y * N' / Q * Q : ℕ) : ℤ))) ∨
          (¬ (0 ≤ (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j ∧
            (w.aux_decl_33 β).repr (T.aux_sym_2277 β N' (true, u') o) j < ((Y * N' / Q * Q : ℕ) : ℤ)))) := by
          unfold aux_sym_297
          refine (measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
          obtain ⟨j, hj, hB⟩ := ho
          exact Set.mem_biUnion hj hB
      _ ≤ ∑ _j ∈ (Finset.univ : Finset w.D), 2 * ((2 * a + Q) / ((Y : ℝ) * N')) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          have aux_sym_6598 : ∀ A B : aux_sym_1797 → Prop, aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B := by
            intro A B
            unfold aux_sym_297
            rw [Set.setOf_or]
            exact measureReal_union_le _ _
          refine (aux_sym_6598 _ _).trans ?_
          linarith [h_step_1173 j, h_step_34738 j]
      _ = 2 * Fintype.card w.D * (2 * t + Q / ((Y : ℝ) * N')) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_step_6211]
          field_simp

end aux_sym_9833.Field.AuxNs305.MeasureGaloisNs224

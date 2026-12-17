module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureZmodNnrealLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs5630

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

theorem aux_le_lem_8408 {A B : aux_sym_1797 → Prop} (h : ∀ o, A o → B o) : aux_sym_297 A ≤ aux_sym_297 B := by
  unfold aux_sym_297
  exact measureReal_mono (fun o ho => h o ho)

theorem aux_le_lem_3054 (A B : aux_sym_1797 → Prop) : aux_sym_297 (fun o => A o ∨ B o) ≤ aux_sym_297 A + aux_sym_297 B := by
  unfold aux_sym_297
  rw [show {o | A o ∨ B o} = {o | A o} ∪ {o | B o} from Set.ofPred_or]
  exact measureReal_union_le _ _

theorem sum_le_lem_240 {ι : Type} [Fintype ι] (A : ι → aux_sym_1797 → Prop) :
    aux_sym_297 (fun o => ∃ i, A i o) ≤ ∑ i, aux_sym_297 (A i) := by
  unfold aux_sym_297
  rw [show {o | ∃ i, A i o} = ⋃ i, {o | A i o} by ext; simp]
  exact measureReal_iUnion_fintype_le _

theorem card_le_of_zmod_finset_lem_6 {n : ℕ} [NeZero n] {P : ZMod n → Prop} (s : Finset ℕ)
    (h : ∀ y, P y → y.val ∈ s) : aux_sym_10343.aux_sym_297 P ≤ (s.card : ℝ) / n := by
  classical
  unfold aux_sym_10343.aux_sym_297
  rw [ZMod.card]
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  apply div_le_div_of_nonneg_right _ hn.le
  exact_mod_cast Finset.card_le_card_of_injOn (fun y : ZMod n => y.val)
    (fun y hy => h y (Finset.mem_filter.mp hy).2)
    (fun y _ z _ hyz => ZMod.val_injective n hyz)

theorem le_of_zmod_lem_64 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} (hX : AuxNs2909 X) {D : ℝ} (hD : 0 ≤ D) :
    aux_sym_297 (fun o => ((X o).val : ℝ) < D ∨ (q : ℝ) - D ≤ (X o).val) ≤ 2 * (D + 1) / q := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set c : ℕ := ⌈D⌉₊ with hc
  have h_step_36264 : (c : ℝ) < D + 1 := Nat.ceil_lt_add_one hD
  have h_step_3241 : D ≤ c := Nat.le_ceil D
  rw [aux_sym_1069.aux_eq_lem_2616 hX (fun y => (y.val : ℝ) < D ∨ (q : ℝ) - D ≤ y.val)]
  refine le_trans (card_le_of_zmod_finset_lem_6 (Finset.range c ∪ Finset.Ico (q - c) q) ?_) ?_
  · intro y hy
    rcases hy with hy | hy
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by exact_mod_cast hy.trans_le h_step_3241))
    · refine Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨?_, ZMod.val_lt y⟩)
      have : (q : ℝ) ≤ y.val + c := by linarith
      have : q ≤ y.val + c := by exact_mod_cast this
      omega
  · have hcard : ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) ≤ 2 * c := by
      have h1 := Finset.card_union_le (Finset.range c) (Finset.Ico (q - c) q)
      rw [Finset.card_range, Nat.card_Ico] at h1
      have h2 : c + (q - (q - c)) ≤ 2 * c := by omega
      exact_mod_cast h1.trans h2
    calc ((Finset.range c ∪ Finset.Ico (q - c) q).card : ℝ) / q ≤ 2 * c / q :=
          div_le_div_of_nonneg_right hcard hq.le
      _ ≤ 2 * (D + 1) / q := by gcongr

def finsetSumDef_70 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} (b : ℤ) (X : aux_sym_2880 (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) : ℤ :=
  ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l), ((l : ℕ).choose i : ℤ) * b ^ ((l : ℕ) - i) *
    ((X (k, l)).val : ℤ)

theorem aux_le_lem_1986 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 ≤ K)
    (hF : AuxNs3837 K Q) {b : ℤ} (hb : |b| ≤ 2) (X : aux_sym_2880 (κ := κ) Q) (k : Fin κ) (i : Fin (m + 1)) :
    K * |((finsetSumDef_70 b X k i : ℤ) : ℝ)| ≤ Q i := by
  have hb' : |(b : ℝ)| ≤ 3 := by
    have : ((|b| : ℤ) : ℝ) ≤ 2 := by exact_mod_cast hb
    rw [← Int.cast_abs]; linarith
  have habs : |((finsetSumDef_70 b X k i : ℤ) : ℝ)| ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
      ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := by
    unfold finsetSumDef_70
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    have aux_sym_6589 : (((X (k, l)).val : ℕ) : ℝ) ≤ Q l := by exact_mod_cast (ZMod.val_lt (X (k, l))).le
    have hp : |(b : ℝ)| ^ ((l : ℕ) - i) ≤ 3 ^ ((l : ℕ) - i) := pow_le_pow_left₀ (abs_nonneg _) hb' _
    gcongr
  calc K * |((finsetSumDef_70 b X k i : ℤ) : ℝ)|
      ≤ K * ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l := mul_le_mul_of_nonneg_left habs hK
    _ = ∑ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
          ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * Q l * K := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ ≤ Q i := hF i

theorem zmod_eq_lem_185 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : aux_sym_2880 (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) :
    aux_decl_229 b X (k, i) = ((((X (k, i)).val : ℤ) + finsetSumDef_70 b X k i : ℤ) : ZMod (Q i)) := by
  simp only [aux_decl_229, finsetSumDef_70]
  push_cast
  simp

theorem aux_eq_lem_7590 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] (b : ℤ) (X : aux_sym_2880 (κ := κ) Q)
    (k : Fin κ) (i : Fin (m + 1)) (h0 : 0 ≤ ((X (k, i)).val : ℤ) + finsetSumDef_70 b X k i)
    (h1 : ((X (k, i)).val : ℤ) + finsetSumDef_70 b X k i < Q i) :
    ((aux_decl_229 b X (k, i)).val : ℤ) = ((X (k, i)).val : ℤ) + finsetSumDef_70 b X k i := by
  rw [zmod_eq_lem_185, ZMod.val_intCast, Int.emod_eq_of_lt h0 (by exact_mod_cast h1)]

theorem aux_le_lem_1084 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : AuxNs3837 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q} (hB : AuxNs2909 B) (k : Fin κ)
    (i : Fin (m + 1)) :
    aux_sym_297 (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + finsetSumDef_70 b (B o) k i ∧
      ((B o (k, i)).val : ℤ) + finsetSumDef_70 b (B o) k i < Q i)) ≤ 2 / K + 2 / Q i := by
  have hQ : (0 : ℝ) < Q i := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have hBc : AuxNs2909 fun o => B o (k, i) := (aux_iff_lem_1763.1 hB).1 (k, i)
  have hD : 0 ≤ (Q i : ℝ) / K := div_nonneg hQ.le hK.le
  calc _ ≤ aux_sym_297 (fun o => (((B o (k, i)).val : ℕ) : ℝ) < (Q i : ℝ) / K ∨
        (Q i : ℝ) - (Q i : ℝ) / K ≤ (((B o (k, i)).val : ℕ) : ℝ)) := by
        refine aux_le_lem_8408 fun o ho => ?_
        have hs := aux_le_lem_1986 hK.le hF hb (B o) k i
        have hs' : |((finsetSumDef_70 b (B o) k i : ℤ) : ℝ)| ≤ (Q i : ℝ) / K := by
          rw [le_div_iff₀ hK]; linarith
        have hab := abs_le.mp hs'
        by_contra hc
        push Not at hc
        apply ho
        constructor
        · have : (0 : ℝ) ≤ (((B o (k, i)).val : ℕ) : ℝ) + ((finsetSumDef_70 b (B o) k i : ℤ) : ℝ) := by linarith
          exact_mod_cast this
        · have : (((B o (k, i)).val : ℕ) : ℝ) + ((finsetSumDef_70 b (B o) k i : ℤ) : ℝ) < Q i := by linarith
          exact_mod_cast this
    _ ≤ 2 * ((Q i : ℝ) / K + 1) / Q i := le_of_zmod_lem_64 hBc hD
    _ = 2 / K + 2 / Q i := by field_simp

theorem le_of_zmod_lem_76 {κ m : ℕ} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] {K : ℝ} (hK : 0 < K)
    (hF : AuxNs3837 K Q) {b : ℤ} (hb : |b| ≤ 2) {B : aux_sym_1797 → aux_sym_2880 (κ := κ) Q} (hB : AuxNs2909 B) {M : ℕ} [NeZero M]
    {τ : ℝ} {E : AuxStruct196 κ m → aux_sym_1797 → ZMod M} (hE : AuxNs1163 τ E (fun α o => ((B o α).val : ℤ))) (k : Fin κ)
    (i : Fin (m + 1)) :
    aux_sym_297 (fun o => aux_decl_229 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) (k, i) ≠
             aux_sym_4713 M (aux_sym_1850 fun o => aux_decl_229 b (B o) (k, i)) o) ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
  classical
  calc _ ≤ aux_sym_297 (fun o => (∃ l : Fin (m + 1), E (k, l) o ≠ aux_sym_4713 M (fun o => ((B o (k, l)).val : ℤ)) o) ∨
        ¬ (0 ≤ ((B o (k, i)).val : ℤ) + finsetSumDef_70 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + finsetSumDef_70 b (B o) k i < Q i)) := by
        refine aux_le_lem_8408 fun o ho => ?_
        by_contra hc
        push Not at hc
        obtain ⟨hl, h0, h1⟩ := hc
        apply ho
        simp only [aux_sym_4713] at hl
        simp only [aux_sym_4713, aux_sym_1850]
        rw [aux_eq_lem_7590 b (B o) k i h0 h1, zmod_eq_lem_185 (κ := κ) (Q := fun _ : Fin (m + 1) => M) b (fun β => E β o) k i]
        simp only [finsetSumDef_70]
        push_cast
        simp [hl]
    _ ≤ aux_sym_297 (fun o => ∃ l : Fin (m + 1), E (k, l) o ≠ aux_sym_4713 M (fun o => ((B o (k, l)).val : ℤ)) o) +
        aux_sym_297 (fun o => ¬ (0 ≤ ((B o (k, i)).val : ℤ) + finsetSumDef_70 b (B o) k i ∧
          ((B o (k, i)).val : ℤ) + finsetSumDef_70 b (B o) k i < Q i)) := aux_le_lem_3054 _ _
    _ ≤ (m + 1) * τ + (2 / K + 2 / Q i) := by
        gcongr
        · refine (sum_le_lem_240 _).trans ?_
          calc ∑ l : Fin (m + 1), aux_sym_297 (fun o => E (k, l) o ≠ aux_sym_4713 M (fun o => ((B o (k, l)).val : ℤ)) o)
              ≤ ∑ _l : Fin (m + 1), τ := Finset.sum_le_sum fun l _ => hE.2 (k, l)
            _ = (m + 1) * τ := by simp
        · exact aux_le_lem_1084 hK hF hb hB k i

end aux_sym_10207.AuxNs5630
